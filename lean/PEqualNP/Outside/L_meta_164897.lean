import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164897_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164897_aux

theorem PEqualNP.Outside.L_meta_164897 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18438018216033841376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_164897_aux.witness, PEqualNP.Outside.L_meta_164897_aux.basis, by decide, ?_⟩
  decide +kernel
