import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145412_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145412_aux

theorem PEqualNP.Outside.L_meta_145412 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124988953138320725 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145412_aux.witness, PEqualNP.Outside.L_meta_145412_aux.basis, by decide, ?_⟩
  decide +kernel
