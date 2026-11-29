import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62926

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [14, 6]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.and, [19, 18]⟩], 20⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_62926

theorem PEqualNP.Outside.L_meta_62926 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790115 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62926.C0, PEqualNP.Outside.L_meta_62926.ok0, by decide, by decide, by decide +kernel⟩
