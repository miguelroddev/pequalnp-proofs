import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57526_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def circ : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [2, 3] },
      { op := GateOp.not, inputs := [4] },
      { op := GateOp.and, inputs := [5, 6] },
      { op := GateOp.and, inputs := [1, 7] },
      { op := GateOp.or, inputs := [6, 9] },
      { op := GateOp.not, inputs := [10] },
      { op := GateOp.and, inputs := [0, 11] },
      { op := GateOp.or, inputs := [0, 11] },
      { op := GateOp.not, inputs := [12] },
      { op := GateOp.or, inputs := [8, 13] },
      { op := GateOp.and, inputs := [14, 15] },
      { op := GateOp.not, inputs := [16] }],
    output := 17 }

theorem circ_ok : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57526_aux

theorem PEqualNP.Outside.L_meta_57526 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409137 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨PEqualNP.Outside.L_meta_57526_aux.circ, PEqualNP.Outside.L_meta_57526_aux.circ_ok, by decide, by decide +kernel⟩
