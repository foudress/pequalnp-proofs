import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149424_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149424_aux

theorem PEqualNP.Outside.L_meta_149424 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12587011258234883276 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149424_aux.witness, PEqualNP.Outside.L_meta_149424_aux.basis, by decide, ?_⟩
  decide +kernel
