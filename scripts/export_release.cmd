@echo off
setlocal
python -B "%~dp0..\Verification\export_release.py" %*
exit /b %errorlevel%
