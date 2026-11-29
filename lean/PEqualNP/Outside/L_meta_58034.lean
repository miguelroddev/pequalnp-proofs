import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58034_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def circ : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 2] },
      { op := GateOp.and, inputs := [1, 2] },
      { op := GateOp.and, inputs := [1, 5] },
      { op := GateOp.or, inputs := [4, 5] },
      { op := GateOp.and, inputs := [4, 6] },
      { op := GateOp.or, inputs := [7, 8] },
      { op := GateOp.not, inputs := [9] },
      { op := GateOp.or, inputs := [10, 11] },
      { op := GateOp.or, inputs := [0, 13] },
      { op := GateOp.not, inputs := [14] },
      { op := GateOp.and, inputs := [9, 14] },
      { op := GateOp.and, inputs := [12, 15] },
      { op := GateOp.or, inputs := [16, 17] }],
    output := 18 }

theorem circ_ok : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58034_aux

theorem PEqualNP.Outside.L_meta_58034 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2214576 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨PEqualNP.Outside.L_meta_58034_aux.circ, PEqualNP.Outside.L_meta_58034_aux.circ_ok, by decide, by decide +kernel⟩
