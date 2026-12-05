import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169821_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 0]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169821_aux

theorem PEqualNP.Outside.L_meta_169821 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13817043655694729151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169821_aux.witness, PEqualNP.Outside.L_meta_169821_aux.basis, by decide, ?_⟩
  decide +kernel
