import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169274_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169274_aux

theorem PEqualNP.Outside.L_meta_169274 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459528347356692480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_169274_aux.witness, PEqualNP.Outside.L_meta_169274_aux.basis, by decide, ?_⟩
  decide +kernel
