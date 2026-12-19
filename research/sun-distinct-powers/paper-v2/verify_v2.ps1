param([switch]$Create)
$ErrorActionPreference = 'Stop'
$files = @('main_v2.tex','frontmatter.tex','fourier.tex','thin.tex','finite.tex','cyclic_coefficients.tex','small_widths.tex','assembly.tex','references.tex','main_v2.pdf','compile_v2.ps1','supplement.tex','supplement_pool.tex','supplement_fourier.tex','supplement.pdf','REPRODUCIBILITY.md','V1_CORRECTIONS.md','verify_v2.ps1','.gitattributes','ZENODO_V2_RELEASE_NOTES.md')
$evidenceRoot = Join-Path $PSScriptRoot 'evidence'
$files += @(Get-ChildItem -LiteralPath $evidenceRoot -Recurse -File | Where-Object {
  $_.FullName -notmatch '[\\/](\.audit-cache|__pycache__)[\\/]'
} | ForEach-Object { $_.FullName.Substring($PSScriptRoot.Length+1).Replace('\','/') } | Sort-Object)
$manifest = Join-Path $PSScriptRoot 'SHA256SUMS.txt'
$actual = foreach ($name in $files) {
    $entry = Get-FileHash -Algorithm SHA256 -LiteralPath (Join-Path $PSScriptRoot $name)
    "$($entry.Hash.ToLowerInvariant())  $name"
}
if ($Create) { Set-Content -LiteralPath $manifest -Value $actual }
elseif (Compare-Object @(Get-Content -LiteralPath $manifest) @($actual)) {
    throw 'SHA-256 verification failed'
} else { 'SHA-256 verification passed' }




