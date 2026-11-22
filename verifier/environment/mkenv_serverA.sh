#!/bin/bash
set -e
~/miniforge3/bin/conda create -y -p $SERVER_A_ROOT/lbbcert/env -c conda-forge python=3.11 numpy scipy pip
$SERVER_A_ROOT/lbbcert/env/bin/pip install python-flint==0.9.0
$SERVER_A_ROOT/lbbcert/env/bin/python -c "import numpy, scipy, flint; print('ENV_OK', numpy.__version__, scipy.__version__, flint.__version__)"
echo MKENV_DONE
