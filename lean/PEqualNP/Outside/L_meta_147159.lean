import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147159_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147159_aux

theorem PEqualNP.Outside.L_meta_147159 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5782621921543716864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147159_aux.witness, PEqualNP.Outside.L_meta_147159_aux.basis, by decide, ?_⟩
  decide +kernel
