import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158002_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [10, 1]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158002_aux

theorem PEqualNP.Outside.L_meta_158002 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771751801334844620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158002_aux.witness, PEqualNP.Outside.L_meta_158002_aux.basis, by decide, ?_⟩
  decide +kernel
