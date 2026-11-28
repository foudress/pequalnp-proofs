import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53522

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 4]⟩,
      ⟨GateOp.or, [10, 5]⟩,
      ⟨GateOp.or, [11, 1]⟩,
      ⟨GateOp.or, [11, 6]⟩,
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [14, 9]⟩,
      ⟨GateOp.and, [15, 13]⟩,
      ⟨GateOp.or, [3, 7]⟩,
      ⟨GateOp.or, [17, 8]⟩,
      ⟨GateOp.and, [18, 12]⟩,
      ⟨GateOp.or, [19, 16]⟩
    ],
    output := 20 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (817144 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_53522

theorem PEqualNP.Outside.L_meta_53522 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (817144 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  ⟨PEqualNP.Outside.L_meta_53522.ckt, PEqualNP.Outside.L_meta_53522.mono, by decide, PEqualNP.Outside.L_meta_53522.rep⟩
