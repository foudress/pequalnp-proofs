import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151232_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151232_aux

theorem PEqualNP.Outside.L_meta_151232 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229705894288747756 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151232_aux.witness, PEqualNP.Outside.L_meta_151232_aux.basis, by decide, ?_⟩
  decide +kernel
