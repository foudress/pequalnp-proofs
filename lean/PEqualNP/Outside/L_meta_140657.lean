import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140657_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [9, 3]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140657_aux

theorem PEqualNP.Outside.L_meta_140657 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374910784321914880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140657_aux.witness, PEqualNP.Outside.L_meta_140657_aux.basis, by decide, ?_⟩
  decide +kernel
