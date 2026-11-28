import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58442

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.and, [2, 4]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [7, 17]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58442

theorem PEqualNP.Outside.L_meta_58442 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164517 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58442.C0, PEqualNP.Outside.L_meta_58442.ok0, by decide, by decide +kernel⟩
