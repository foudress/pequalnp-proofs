import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143419_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143419_aux

theorem PEqualNP.Outside.L_meta_143419 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361711902424764175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143419_aux.witness, PEqualNP.Outside.L_meta_143419_aux.basis, by decide, ?_⟩
  decide +kernel
