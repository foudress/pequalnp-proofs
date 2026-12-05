import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141512_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141512_aux

theorem PEqualNP.Outside.L_meta_141512 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445883091677147328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141512_aux.witness, PEqualNP.Outside.L_meta_141512_aux.basis, by decide, ?_⟩
  decide +kernel
