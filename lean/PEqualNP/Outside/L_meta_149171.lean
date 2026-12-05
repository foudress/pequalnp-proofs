import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149171_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149171_aux

theorem PEqualNP.Outside.L_meta_149171 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073435852719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149171_aux.witness, PEqualNP.Outside.L_meta_149171_aux.basis, by decide, ?_⟩
  decide +kernel
