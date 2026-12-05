import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142509_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142509_aux

theorem PEqualNP.Outside.L_meta_142509 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709551547 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142509_aux.witness, PEqualNP.Outside.L_meta_142509_aux.basis, by decide, ?_⟩
  decide +kernel
