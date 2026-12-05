import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151640_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151640_aux

theorem PEqualNP.Outside.L_meta_151640 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6144129616631321941 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151640_aux.witness, PEqualNP.Outside.L_meta_151640_aux.basis, by decide, ?_⟩
  decide +kernel
