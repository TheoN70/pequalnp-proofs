import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58926

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [10, 16]⟩], 17⟩

theorem ok0 : FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58926

theorem PEqualNP.Outside.L_meta_58926 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2297269 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_58926.C0, PEqualNP.Outside.L_meta_58926.ok0, by decide, by decide +kernel⟩
