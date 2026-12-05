import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140470_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140470_aux

theorem PEqualNP.Outside.L_meta_140470 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723554172157952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140470_aux.witness, PEqualNP.Outside.L_meta_140470_aux.basis, by decide, ?_⟩
  decide +kernel
