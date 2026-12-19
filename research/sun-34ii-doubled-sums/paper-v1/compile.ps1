$ErrorActionPreference = 'Stop'
$root = $PSScriptRoot
$work = $null
$oldEpoch = $env:SOURCE_DATE_EPOCH
Push-Location -LiteralPath $root
try {
    if (-not $env:SOURCE_DATE_EPOCH) { $env:SOURCE_DATE_EPOCH = '1797638400' }
    $work = Join-Path $root ('.latex-build.' + [Guid]::NewGuid().ToString('N'))
    New-Item -ItemType Directory -Path $work | Out-Null
    if ($env:TECTONIC -or (Get-Command tectonic -ErrorAction SilentlyContinue)) {
        $engine = if ($env:TECTONIC) { $env:TECTONIC } else { 'tectonic' }
        & $engine --version
        & $engine -X compile --keep-logs --outdir $work main.tex
        if ($LASTEXITCODE -ne 0) { throw 'Tectonic failed.' }
    }
    elseif (Get-Command latexmk -ErrorAction SilentlyContinue) {
        & latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error "-outdir=$work" main.tex
        if ($LASTEXITCODE -ne 0) { throw 'latexmk failed.' }
    }
    elseif (Get-Command pdflatex -ErrorAction SilentlyContinue) {
        foreach ($pass in 1..3) {
            & pdflatex -interaction=nonstopmode -halt-on-error -file-line-error "-output-directory=$work" main.tex
            if ($LASTEXITCODE -ne 0) { throw 'pdflatex failed.' }
        }
    }
    else { throw 'Install Tectonic or TeX Live (latexmk or pdflatex).' }

    $log = Get-Content -LiteralPath (Join-Path $work 'main.log')
    $errors = @($log -match '^!|[.]tex:[0-9]+: (LaTeX Error|Undefined control sequence)').Count
    $undefined = @($log -match 'Warning: (Reference|Citation).*undefined|There were undefined references').Count
    $overH = @($log -match 'Overfull \\hbox').Count
    $overV = @($log -match 'Overfull \\vbox').Count
    $missing = @($log -match 'Missing character:').Count
    Write-Output "LaTeX errors: $errors; undefined references: $undefined; Overfull hbox: $overH; Overfull vbox: $overV; missing characters: $missing"
    if ($errors -or $undefined -or $overH -or $overV -or $missing) { throw 'PDF quality check failed; inspect the engine log.' }
    Copy-Item -LiteralPath (Join-Path $work 'main.pdf') -Destination (Join-Path $root 'main.pdf') -Force
}
finally {
    $env:SOURCE_DATE_EPOCH = $oldEpoch
    if ($work -and (Test-Path -LiteralPath $work)) { Remove-Item -LiteralPath $work -Recurse -Force }
    Pop-Location
}
