/- Checks, with plain `lean`, that the `.olean` the driver wrote for `Broken.lean` carries the edited
definition: under the original `f` this file has an error. -/
import RetainFixture.Lib

example : RetainFixture.f 0 = 2 := by decide
