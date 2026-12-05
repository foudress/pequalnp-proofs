import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160395_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [6, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160395_aux

theorem PEqualNP.Outside.L_meta_160395 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462602775162880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_160395_aux.witness, PEqualNP.Outside.L_meta_160395_aux.basis, by decide, ?_⟩
  decide +kernel
