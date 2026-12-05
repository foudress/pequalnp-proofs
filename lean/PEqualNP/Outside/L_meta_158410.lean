import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158410_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158410_aux

theorem PEqualNP.Outside.L_meta_158410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4503668347899920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158410_aux.witness, PEqualNP.Outside.L_meta_158410_aux.basis, by decide, ?_⟩
  decide +kernel
