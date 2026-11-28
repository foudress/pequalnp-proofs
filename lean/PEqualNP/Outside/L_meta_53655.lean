import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53655

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [10, 6]⟩,
      ⟨GateOp.or, [0, 2]⟩,
      ⟨GateOp.or, [3, 7]⟩,
      ⟨GateOp.or, [13, 8]⟩,
      ⟨GateOp.and, [14, 12]⟩,
      ⟨GateOp.or, [15, 4]⟩,
      ⟨GateOp.or, [16, 5]⟩,
      ⟨GateOp.or, [13, 9]⟩,
      ⟨GateOp.and, [18, 11]⟩,
      ⟨GateOp.or, [19, 17]⟩
    ],
    output := 20 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (1948411 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_53655

theorem PEqualNP.Outside.L_meta_53655 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1948411 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  ⟨PEqualNP.Outside.L_meta_53655.ckt, PEqualNP.Outside.L_meta_53655.mono, by decide, PEqualNP.Outside.L_meta_53655.rep⟩
