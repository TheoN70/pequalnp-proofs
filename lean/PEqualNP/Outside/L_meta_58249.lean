import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58249

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [2, 0]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.and, [1, 13]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.or, [15, 17]⟩], 18⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58249

theorem PEqualNP.Outside.L_meta_58249 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270585145 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58249.C0, PEqualNP.Outside.L_meta_58249.ok0, by decide, by decide +kernel⟩
