import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140655_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [1, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140655_aux

theorem PEqualNP.Outside.L_meta_140655 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757240726044295232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140655_aux.witness, PEqualNP.Outside.L_meta_140655_aux.basis, by decide, ?_⟩
  decide +kernel
