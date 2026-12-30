@echo off
setlocal EnableExtensions
pushd "%~dp0" || exit /b 1
if /i "%VSCMD_ARG_TGT_ARCH%"=="x64" goto compile
set "FINDER=%ProgramFiles(x86)%\Microsoft Visual Studio\Installer\vswhere.exe"
if not exist "%FINDER%" goto missing
for /f "usebackq tokens=*" %%i in (`"%FINDER%" -latest -products * -requires Microsoft.VisualStudio.Component.VC.Tools.x86.x64 -property installationPath`) do set "VSROOT=%%i"
if not defined VSROOT goto missing
call "%VSROOT%\VC\Auxiliary\Build\vcvars64.bat" -vcvars_ver=14.40
if errorlevel 1 goto missing
:compile
if not exist build mkdir build
cd /d build || exit /b 1
for %%m in (wall live) do (
    cl /nologo /EHsc /std:c++17 /openmp /W3 /O2 /fp:strict /arch:AVX2 /utf-8 /LD "..\src\%%m.cpp" /Fe:%%m.dll /Fo:%%m.obj
    if errorlevel 1 goto failed
)
popd
exit /b 0
:missing
echo Open an x64 Visual Studio Developer Command Prompt with MSVC 14.40, then rerun build.cmd.
:failed
popd
exit /b 1
