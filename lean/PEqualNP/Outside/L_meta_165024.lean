import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165024_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 0]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165024_aux

theorem PEqualNP.Outside.L_meta_165024 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459566426250420898 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165024_aux.witness, PEqualNP.Outside.L_meta_165024_aux.basis, by decide, ?_⟩
  decide +kernel
