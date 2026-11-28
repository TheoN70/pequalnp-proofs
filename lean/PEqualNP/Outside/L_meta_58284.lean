import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58284

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [14, 17]⟩], 18⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58284

theorem PEqualNP.Outside.L_meta_58284 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699327 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58284.C0, PEqualNP.Outside.L_meta_58284.ok0, by decide, by decide +kernel⟩
