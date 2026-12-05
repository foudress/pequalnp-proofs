import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170421_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170421_aux

theorem PEqualNP.Outside.L_meta_170421 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757382012143140864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170421_aux.witness, PEqualNP.Outside.L_meta_170421_aux.basis, by decide, ?_⟩
  decide +kernel
