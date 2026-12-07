'''
Script to build pip source package.

The version is read from and written to `telingo/__init__.py`.
'''

import argparse
from os.path import dirname, join
from re import escape, finditer, search, sub
from subprocess import check_call, check_output

NAME = 'telingo'
VERSION_PATH = join(dirname(dirname(__file__)), 'telingo', '__init__.py')
VERSION_REGEX = r'''__version__[ ]*=[ ]*['"]([0-9]+\.[0-9]+\.[0-9]+)(\.post[0-9]+)?['"]'''


def adjust_version(url):
    '''
    Adjust the version in the package to the next post release.
    '''
    with open(VERSION_PATH, encoding='utf-8') as fr:
        source = fr.read()
    m = search(VERSION_REGEX, source)
    assert m is not None
    version = m.group(1)

    package_regex = NAME.replace('-', '[-_]')
    pip = check_output(['curl', '-sL', '{}/{}'.format(url, NAME)]).decode()

    post = 0
    for m in finditer(r'{}-{}\.tar\.gz'.format(package_regex, escape(version)), pip):
        post = max(post, 1)

    for m in finditer(r'{}-{}\.post([0-9]+)\.tar\.gz'.format(package_regex, escape(version)), pip):
        post = max(post, int(m.group(1)) + 1)

    for m in finditer(r'{}-{}\.post([0-9]+).*\.whl'.format(package_regex, escape(version)), pip):
        post = max(post, int(m.group(1)))

    full = '{}.post{}'.format(version, post) if post > 0 else version
    with open(VERSION_PATH, 'w', encoding='utf-8') as fw:
        fw.write(sub(VERSION_REGEX, '__version__ = "{}"'.format(full), source, 1))


def run():
    parser = argparse.ArgumentParser(description='Build source package.')
    parser.add_argument('--release', action='store_true', help='Build release package.')
    args = parser.parse_args()
    if args.release:
        url = 'https://pypi.org/simple'
    else:
        url = 'https://test.pypi.org/simple'

    adjust_version(url)
    check_call(['python3', '-m', 'build'])


if __name__ == "__main__":
    run()
