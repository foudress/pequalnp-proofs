import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168538_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168538_aux

theorem PEqualNP.Outside.L_meta_168538 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428994593073721584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168538_aux.witness, PEqualNP.Outside.L_meta_168538_aux.basis, by decide, ?_⟩
  decide +kernel
