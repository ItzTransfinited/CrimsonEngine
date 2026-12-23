@echo off
setlocal
cd /d "%~dp0"

where gcc >nul 2>nul
if errorlevel 1 (
    echo GCC not found. Put MinGW-w64 GCC on PATH.
    exit /b 1
)

for %%F in ("weights\solar_flare.bin" "weights\final_destination.bin" "Perfect2023.bin") do (
    if not exist "%%~F" (
        echo Missing file: %%~F
        exit /b 1
    )
)

gcc -O3 -DCE_EMBEDDED -static -s main.c embedded.S -o CrimsonEngine.exe -lm
if errorlevel 1 exit /b 1

echo Built CrimsonEngine.exe
exit /b 0
