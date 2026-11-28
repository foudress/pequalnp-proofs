import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53632

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [0, 1]⟩,
      ⟨GateOp.or, [10, 4]⟩,
      ⟨GateOp.or, [11, 5]⟩,
      ⟨GateOp.or, [2, 6]⟩,
      ⟨GateOp.or, [13, 12]⟩,
      ⟨GateOp.or, [13, 8]⟩,
      ⟨GateOp.or, [15, 9]⟩,
      ⟨GateOp.and, [16, 12]⟩,
      ⟨GateOp.or, [17, 3]⟩,
      ⟨GateOp.or, [18, 7]⟩,
      ⟨GateOp.and, [19, 14]⟩
    ],
    output := 20 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rep : Represents (fun (u : Fin 4) (v : Fin 6) => (1883964 : ℕ).testBit (6 * u.val + v.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_53632

theorem PEqualNP.Outside.L_meta_53632 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1883964 : ℕ).testBit (6 * u.val + v.val)) 11 :=
  ⟨PEqualNP.Outside.L_meta_53632.ckt, PEqualNP.Outside.L_meta_53632.mono, by decide, PEqualNP.Outside.L_meta_53632.rep⟩
