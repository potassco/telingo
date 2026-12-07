# Deployment

Releases are deployed on [pypi] whenever a tag of form `vMajor.Minor.Revision`
is pushed. The version of the package is derived from the tag. Furthermore, the
deployment workflow can be triggered manually to deploy test releases on
[test.pypi].

For this to work, the workflow has to be granted permission to deploy on the
two services. Please follow this packaging [guide] to setup your accounts
accordingly. We also recommend to setup a github [environment] to restrict
which contributors can deploy packages.

## Documentation

The documentation is published to GitHub Pages whenever a release tag is
pushed. To enable this, go to the repository's **Settings**, open **Pages**,
and set the **Source** under **Build and deployment** to **GitHub Actions**.
The documentation is then available at <https://docs.potassco.org/telingo/>.

[environment]: https://docs.github.com/en/actions/deployment/targeting-different-environments/using-environments-for-deployment/
[guide]: https://packaging.python.org/en/latest/guides/publishing-package-distribution-releases-using-github-actions-ci-cd-workflows/
[pypi]: https://pypi.org/
[test.pypi]: https://test.pypi.org/
