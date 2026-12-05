import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144808_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144808_aux

theorem PEqualNP.Outside.L_meta_144808 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085047624745549566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144808_aux.witness, PEqualNP.Outside.L_meta_144808_aux.basis, by decide, ?_⟩
  decide +kernel
