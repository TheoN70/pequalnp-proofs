import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66640

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.and, [11, 0]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [8, 18]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.or, [19, 14]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [3, 17]⟩, ⟨GateOp.and, [4, 0]⟩, ⟨GateOp.or, [21, 6]⟩, ⟨GateOp.or, [16, 21]⟩, ⟨GateOp.and, [25, 23]⟩, ⟨GateOp.or, [26, 1]⟩, ⟨GateOp.and, [20, 28]⟩, ⟨GateOp.or, [22, 27]⟩, ⟨GateOp.or, [29, 30]⟩], 31⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_66640

theorem PEqualNP.Outside.L_meta_66640 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3159798007 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_66640.C0, PEqualNP.Outside.L_meta_66640.ok0, by decide, by decide, by decide +kernel⟩
