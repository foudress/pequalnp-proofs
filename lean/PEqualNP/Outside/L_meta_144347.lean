import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144347_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [4, 4]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [3, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144347_aux

theorem PEqualNP.Outside.L_meta_144347 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686483949862912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144347_aux.witness, PEqualNP.Outside.L_meta_144347_aux.basis, by decide, ?_⟩
  decide +kernel
