/- A module no edit reaches. Its definition specializes `List.elem` at `Nat`, and the specialization lives in its
`.ir`: Gamma.lean's own `List.contains` on `List Nat` reuses it, so a query that finds this module's `.olean`
without its `.ir` cannot compile. -/
module

public section

namespace Overlay

def hasWidth (xs : List Nat) : Bool := xs.contains 8

theorem side : True := trivial

end Overlay
