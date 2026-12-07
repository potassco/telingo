"""
The main entry point for the telingo application.
"""

import sys

from clingo.app import clingo_main
from clingo.core import Library

from . import TelApp


def main() -> None:
    """
    Run the telingo application.
    """
    lib = Library()
    sys.exit(int(clingo_main(lib, sys.argv[1:], TelApp(lib))))


if __name__ == "__main__":
    main()
