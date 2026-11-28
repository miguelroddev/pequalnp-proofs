import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58706_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def circ : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [3, 4] },
      { op := GateOp.or, inputs := [5, 6] },
      { op := GateOp.and, inputs := [1, 7] },
      { op := GateOp.or, inputs := [3, 7] },
      { op := GateOp.or, inputs := [4, 9] },
      { op := GateOp.and, inputs := [0, 10] },
      { op := GateOp.and, inputs := [1, 10] },
      { op := GateOp.or, inputs := [8, 11] },
      { op := GateOp.or, inputs := [2, 12] },
      { op := GateOp.and, inputs := [1, 14] },
      { op := GateOp.or, inputs := [7, 15] },
      { op := GateOp.or, inputs := [0, 16] },
      { op := GateOp.not, inputs := [17] },
      { op := GateOp.or, inputs := [13, 18] }],
    output := 19 }

theorem circ_ok : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58706_aux

theorem PEqualNP.Outside.L_meta_58706 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270649528 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨PEqualNP.Outside.L_meta_58706_aux.circ, PEqualNP.Outside.L_meta_58706_aux.circ_ok, by decide, by decide +kernel⟩
