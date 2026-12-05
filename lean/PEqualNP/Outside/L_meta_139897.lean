import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139897_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139897_aux

theorem PEqualNP.Outside.L_meta_139897 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152745582746402815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139897_aux.witness, PEqualNP.Outside.L_meta_139897_aux.basis, by decide, ?_⟩
  decide +kernel
