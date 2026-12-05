import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151996_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151996_aux

theorem PEqualNP.Outside.L_meta_151996 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (25769803775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151996_aux.witness, PEqualNP.Outside.L_meta_151996_aux.basis, by decide, ?_⟩
  decide +kernel
