import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140830_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [7, 2]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140830_aux

theorem PEqualNP.Outside.L_meta_140830 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15046755950319947984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140830_aux.witness, PEqualNP.Outside.L_meta_140830_aux.basis, by decide, ?_⟩
  decide +kernel
