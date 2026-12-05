import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149435_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149435_aux

theorem PEqualNP.Outside.L_meta_149435 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063273453412417535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_149435_aux.witness, PEqualNP.Outside.L_meta_149435_aux.basis, by decide, ?_⟩
  decide +kernel
