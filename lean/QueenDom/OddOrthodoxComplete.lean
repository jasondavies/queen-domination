/-
  QueenDom/OddOrthodoxComplete.lean

  Umbrella module re-exporting all five end-to-end kernel-verified odd-board
  orthodox exclusion theorems (Q_47, Q_51, Q_59, Q_63, Q_67).
  Pure Lean 4 core (no Mathlib, no `sorry`, no `native_decide`).
-/
import QueenDom.OddOrthodoxQ47
import QueenDom.OddOrthodoxQ51
import QueenDom.OddOrthodoxQ59
import QueenDom.OddOrthodoxQ63
import QueenDom.OddOrthodoxQ67

namespace QueenDom.OddOrthodoxComplete

export QueenDom.OddOrthodoxQ47 (no_orthodox_cover_q47)
export QueenDom.OddOrthodoxQ51 (no_orthodox_cover_q51)
export QueenDom.OddOrthodoxQ59 (no_orthodox_cover_q59)
export QueenDom.OddOrthodoxQ63 (no_orthodox_cover_q63)
export QueenDom.OddOrthodoxQ67 (no_orthodox_cover_q67)

#print axioms no_orthodox_cover_q47
#print axioms no_orthodox_cover_q51
#print axioms no_orthodox_cover_q59
#print axioms no_orthodox_cover_q63
#print axioms no_orthodox_cover_q67

end QueenDom.OddOrthodoxComplete
