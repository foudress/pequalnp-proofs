import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145214_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145214_aux

theorem PEqualNP.Outside.L_meta_145214 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13906201889675722992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145214_aux.witness, PEqualNP.Outside.L_meta_145214_aux.basis, by decide, ?_⟩
  decide +kernel
