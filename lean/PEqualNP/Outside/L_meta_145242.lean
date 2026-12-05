import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145242_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145242_aux

theorem PEqualNP.Outside.L_meta_145242 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744022169157619 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145242_aux.witness, PEqualNP.Outside.L_meta_145242_aux.basis, by decide, ?_⟩
  decide +kernel
