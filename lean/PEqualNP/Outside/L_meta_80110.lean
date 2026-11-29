import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80110

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [17, 4]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [18, 5]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.and, [23, 15]⟩, ⟨GateOp.or, [20, 16]⟩, ⟨GateOp.or, [2, 26]⟩, ⟨GateOp.and, [24, 27]⟩, ⟨GateOp.or, [25, 28]⟩], 29⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_80110

theorem PEqualNP.Outside.L_meta_80110 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47987237374 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80110.C0, PEqualNP.Outside.L_meta_80110.ok0, by decide, by decide, by decide +kernel⟩
