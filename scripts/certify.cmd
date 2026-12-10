@echo off
setlocal
python -B "%~dp0..\Verification\certify.py" %*
exit /b %errorlevel%
