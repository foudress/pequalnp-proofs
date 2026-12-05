import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142157_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [8, 8]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142157_aux

theorem PEqualNP.Outside.L_meta_142157 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216960113260022784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_142157_aux.witness, PEqualNP.Outside.L_meta_142157_aux.basis, by decide, ?_⟩
  decide +kernel
