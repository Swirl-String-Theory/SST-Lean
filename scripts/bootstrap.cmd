@echo off
setlocal
python -B "%~dp0..\Verification\certify.py" --bootstrap %*
exit /b %errorlevel%
