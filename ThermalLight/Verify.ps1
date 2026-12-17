# Run in PowerShell 7. The requested verification uses no remote proof service.
[CmdletBinding()]
param(
    [string]$ProofFile,
    [switch]$CoreOnly,
    [switch]$SkipLocalReplay
)
$ErrorActionPreference = 'Stop'
$oldPath = $env:PATH
$oldCache = $env:MATHLIB_CACHE_DIR
$oldThreads = $env:LEAN_NUM_THREADS
$hash = '236a8e5180c6fa38b38317886a1c978452aa1b8070dbc82e481d38b6dbb01ac6'
$runtime = if ($env:LOCALAPPDATA) { Join-Path $env:LOCALAPPDATA 'ThermalLean' }
if ($ProofFile) { $ProofFile = (Resolve-Path -LiteralPath $ProofFile).Path }
Push-Location -LiteralPath $PSScriptRoot
try {
    if ($runtime -and (Test-Path -LiteralPath "$runtime\lean-4.34.1-windows\bin\lake.exe")) {
        $env:PATH = "$runtime\lean-4.34.1-windows\bin;$oldPath"
        $env:MATHLIB_CACHE_DIR = "$runtime\Cache"
    }
    if (-not $env:LEAN_NUM_THREADS) { $env:LEAN_NUM_THREADS = '6' }
    if (-not $CoreOnly) {
        if (-not $ProofFile) {
            $ProofFile = Join-Path $PSScriptRoot 'HoffmanBasis.solution.ndjson'
            if ($runtime -and (-not (Test-Path -LiteralPath $ProofFile))) {
                $ProofFile = Join-Path $runtime 'HoffmanBasis.solution.ndjson'
            }
        }
        if (-not (Test-Path -LiteralPath $ProofFile -PathType Leaf)) {
            throw 'Missing solution export. See README.md for the public download and hash.'
        }
        if ((Get-FileHash -LiteralPath $ProofFile -Algorithm SHA256).Hash -ne $hash) {
            throw 'The uncompressed input does not match the published SHA-256.'
        }
        Write-Output "Verified SHA-256 $hash"
    }
    $version = & lean --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.34\.1,') {
        throw "Expected Lean 4.34.1. Found $version"
    }
    Write-Output $version
    & lake build ThermalLight checkThermal
    if ($LASTEXITCODE -ne 0) { throw 'Project build failed.' }
    if (-not $SkipLocalReplay) {
        & lake env leanchecker --verbose ThermalLight
        if ($LASTEXITCODE -ne 0) { throw 'Local module replay failed.' }
        Write-Output 'Local module replay passed.'
    }
    if ($CoreOnly) {
        Write-Output 'Core-only run complete. Odd-zeta independence remains a hypothesis in this run.'
    } else {
        $exe = if ($IsWindows) { '.lake/build/bin/checkThermal.exe' } else { '.lake/build/bin/checkThermal' }
        & lake env $exe $ProofFile
        if ($LASTEXITCODE -ne 0) { throw 'Proof replay or application failed.' }
    }
} finally {
    Pop-Location
    $env:PATH = $oldPath
    $env:MATHLIB_CACHE_DIR = $oldCache
    $env:LEAN_NUM_THREADS = $oldThreads
}
