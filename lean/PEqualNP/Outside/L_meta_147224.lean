import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147224_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [10, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147224_aux

theorem PEqualNP.Outside.L_meta_147224 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (655360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147224_aux.witness, PEqualNP.Outside.L_meta_147224_aux.basis, by decide, ?_⟩
  decide +kernel
