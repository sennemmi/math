param([string]$Tectonic = "$env:LOCALAPPDATA\Programs\Tectonic\0.17.0\tectonic.exe")
$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
try {
    & $Tectonic --keep-logs main_v2.tex
    if ($LASTEXITCODE -ne 0) { throw "Tectonic exit code: $LASTEXITCODE" }
    if (!(Test-Path -LiteralPath main_v2.pdf)) { throw 'PDF not produced' }
    if (Select-String -Path main_v2.log -Pattern 'undefined references|Reference .*undefined|Citation .*undefined') {
        throw 'Unresolved cross-reference or citation'
    }
    & $Tectonic --keep-logs supplement.tex
    if ($LASTEXITCODE -ne 0) { throw "Supplement Tectonic exit code: $LASTEXITCODE" }
    if (!(Test-Path -LiteralPath supplement.pdf)) { throw 'Supplement PDF not produced' }
    foreach ($log in @('main_v2.log','supplement.log')) {
        if (Select-String -Path $log -Pattern 'undefined references|Reference .*undefined|Citation .*undefined|Overfull') {
            throw "Unresolved reference or overfull box in $log"
        }
    }
    Get-FileHash -Algorithm SHA256 -LiteralPath main_v2.pdf,supplement.pdf
} finally { Pop-Location }

