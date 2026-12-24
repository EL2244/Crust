#!/usr/bin/env python3
"""patch.py lean-sail DIR | x86-sail MODEL EXT | x86-lean DIR | arm-lean DIR: the changes to the models and to the Lean that Sail writes for them, in place.
README.md says which of them the theorems lean on."""
import glob, os, re, sys
here = os.path.dirname(os.path.realpath(__file__))


def edit(file, old, new, times=1):
    t = open(file).read()
    if t.count(old) != times: raise SystemExit(f'{file}: {t.count(old)} places for {old!r}')
    open(file, 'w').write(t.replace(old, new))


def at(file, lines, old, new):
    """The same within each of the numbered lines."""
    t = open(file).read().split('\n')
    for n in lines:
        if t[n - 1].count(old) != 1: raise SystemExit(f'{file}:{n}: no place for {old!r}')
        t[n - 1] = t[n - 1].replace(old, new)
    open(file, 'w').write('\n'.join(t))


def sub(file, pattern, new):
    """The same for a regular expression, in one place."""
    t, k = re.subn(pattern, new, open(file).read(), flags=re.M)
    if k != 1: raise SystemExit(f'{file}: {k} places for {pattern!r}')
    open(file, 'w').write(t)


def lean_sail(d):
    # L. the state keeps a list of the bytes that data accesses touch: physical address, and whether it is a store; fetches and table walks are left out
    f = d + '/Sail/ConcurrencyInterfaceV1.lean'
    sub(f, r'monad to run\n', r'\g<0>  accesses : List (Nat × Bool) := []\n')
    sub(f, r'^(?=.*\ndef sail_mem_write)', '''def record (kind : Access_kind arch) (addr n : Nat) (store : Bool) : PreSailM RegisterType c ue Unit :=
  match kind with
  | .AK_ifetch _ | .AK_ttw _ => pure ()
  | _ => modify fun s => { s with accesses := s.accesses ++ (List.range n).map fun j => (addr + j, store) }

''')
    sub(f, r'^(?=.*match req\.value)', '  record req.access_kind addr n true\n')
    sub(f, r'^(?=.*value ← readBytes)', '  record req.access_kind addr n false\n')
    sub(f, r'(⟨default, \(\),[^⟩]*)⟩', r'\1, []⟩')


def arm_lean(d):
    # A. asl_Int: the result is inferred as a natural number, which turns negative values into 0; the source returns an integer
    sub(d + '/Builtins.lean', r'is_unsigned.*\n.*toNat x', r'\g<0> : Int')
    # Q. the quotient of two integers, rounded towards zero, is exact in Sail; the Lean library has floating point numbers for Sail's reals
    real = r' \(to_real (\(← \(asl_Int [\w ]*\)\))\)'
    sub(d + '/Instrs64.lean', rf'RoundTowardsZero \(div_real{real}{real}\)', r'Int.tdiv \1 \2')


def x86_sail(d, ext):
    # 1. names in Lean for the truncating divisions
    edit(d + '/prelude.sail', 'c: "tdiv_int",', 'lean: "Int.tdiv", c: "tdiv_int",', 2)
    edit(d + '/prelude.sail', 'c: "tmod_int",', 'lean: "Int.tmod", c: "tmod_int",', 2)
    # 2. the platform of the model's user-mode emulator, written in Sail: no TLB, MXCSR a register, accesses across pages byte by byte
    body = {'__tlb_lookup': 'function __tlb_lookup(_, _) = None()', '__tlb_insert': 'function __tlb_insert(_, _, _) = ()', '__tlb_flush': 'function __tlb_flush() = ()',
            '__ldmxcsr': 'register __mxcsr : dword\nfunction __ldmxcsr(v) = __mxcsr = v', '__stmxcsr': 'function __stmxcsr() = __mxcsr',
            '__mem_read_crossing': '', '__mem_write_crossing': ''}
    edit(d + '/mem.sail', 'function read_mem_linear(', '''function __mem_read_crossing(addr, n, access) = {
  var r : bits('n) = zeros();
  foreach (i from 0 to (n / 8 - 1)) { r = r | shiftl(sail_mask(n, __read_mem(translate_addr(addr + i, access), 8)), 8 * i) };
  r
}
function __mem_write_crossing(addr, n, data) =
  foreach (i from 0 to (n / 8 - 1)) { __write_mem(translate_addr(addr + i, PT_Write), 8, sail_mask(8, shiftr(data, 8 * i))) }

function read_mem_linear(''')
    # 3, 12. the rest of the platform: memory and seven operations on doubles as in X86Ext.lean, everything else opaque
    lean = {'qword': 'BitVec 64', 'dword': 'BitVec 32', 'word': 'BitVec 16', 'byte': 'BitVec 8', 'fp80': 'BitVec 80', 'unit': 'Unit', 'bool': 'Bool', 'int': 'Int', 'bit': 'BitVec 1',
            'bits(4)': 'BitVec 4', 'bits(84)': 'BitVec 84', 'FPCompareResult': 'FPCompareResult', 'FPClass': 'FPClass', '(qword, bit)': 'BitVec 64 × BitVec 1'}
    opaque = []
    def extern(m):
        name, ty = m[1], m[2]
        if name in body: return m[0] + '\n' + body[name]
        if f'def {name} ' not in open(here + '/X86Ext.lean').read():
            args, result = (x.strip() for x in ty.split('->'))
            args = 'BitVec 4' if args == 'bits(4)' else ' → '.join(f'({lean[x.strip()]})' for x in args.strip('()').split(','))
            opaque.append(f'opaque {name} : {args} → SailM ({lean[result]})\n')
        return f'val {name} = impure {{lean: "X86Ext.{name}", _: "{name}"}} : {ty}'
    t = re.sub(r'^val (__\w+) *: (.*?)(?: *//.*)?$', extern, open(d + '/extern.sail').read(), flags=re.M)
    open(d + '/extern.sail', 'w').write(t)
    open(ext, 'w').write(open(here + '/X86Ext.lean').read().replace('end X86Ext', ''.join(opaque) + 'end X86Ext'))
    # 4. vpshufb under a mask takes one mask bit for each byte (Intel SDM, Vol. 2B, PSHUFB), not one for each 128 bits
    f = d + '/insn_evex_perm.sail'; t = open(f).read().split('\n')
    operands = ''.join(f'    {t[n - 1].strip()}\n' for n in (75, 76, 188, 77))      # modrm, dst, src and vl, as the file's other clauses decode them
    write = t[232].strip().replace('/ eb', '/ 8').replace('packed_permute2(eb', 'packed_binop(PB_Pshufb, 128').replace(', idx', '')      # the masked write of line 233
    at(f, [222], 'evex_exec_binop(PB_Pshufb, 128, pfx)', '{\n' + operands + f'    {write} }}')
    # 11. VEX forms read from memory the bytes of their operand, not always 32 (0F 51-5F, vpermilps, vpermilpd, vcvtpd2dq) or 16 (vmovddup, vcvtdq2pd)
    at(d + '/insn_vex_fp.sail', [443], 'decode_vex_src(256, src)', '''match (src, mp) {
      (XRM_mem(m), MP_F3) if col != 11 => zero_extend(read_mem(32, m) : dword),
      (XRM_mem(m), MP_F2) => zero_extend(read_mem(64, m) : qword),
      (XRM_mem(m), MP_NONE) if col == 10 => if pfx.vex_l then zero_extend(read_mem(128, m) : xmmword) else zero_extend(read_mem(64, m) : qword),
      _ => zero_extend(decode_vex_src(vl, src)) }''')
    half = lambda rest: 'match src2 { XRM_mem(m) if vl == 128 => zero_extend(read_mem(64, m) : qword), _ => ' + rest + ' }'
    at(d + '/insn_vex_fp.sail', [161], '= decode_vex_src(vl, src2)', ': ymmword = ' + half('zero_extend(decode_vex_src(vl, src2))'))
    at(d + '/insn_vex_int.sail', [514], 'decode_vex_src(128, src2)', half('decode_vex_src(128, src2)'))
    for name, lines in ('arith', [604, 623]), ('imm', [201]), ('int', [523, 532]):
        at(f'{d}/insn_vex_{name}.sail', lines, 'decode_vex_src(256, src2)', 'zero_extend(decode_vex_src(vl, src2))')
    # 10. a log of the data accesses by linear address: address, bytes, whether it writes
    edit(d + '/mem.sail', 'function read_mem_linear(', 'register __log : list((qword, int, bool)) = [||]\n\nfunction read_mem_linear(')
    for name, entry in ('read', 'if access != PT_Execute then __log = (addr, n / 8, false) :: __log'), ('write', '__log = (addr, n / 8, true) :: __log'):
        sub(d + '/mem.sail', rf'^function {name}_mem_linear\(.*\n', rf'\g<0>  {entry};\n')


def x86_lean(d):
    # 5. implicit widths are natural numbers
    for f in glob.glob(d + '/*.lean'):
        t = re.sub(r'\{(\w+) : _\}', r'{\1 : Nat}', open(f).read()); open(f, 'w').write(t)
    # 6. deliver_exception recurses without a measure, and becomes opaque
    m = re.search(r'^def deliver_exception (.*?) := (?:do|SailME\.run do)\n.*?\n\n(?=\S|\Z)', open(d + '/Interrupts.lean').read(), re.S | re.M)
    edit(d + '/Interrupts.lean', m[0], f'opaque deliver_exception {m[1]}\n\n')
    # 7. packed_horiz calls a copy of the six operations that reach it, which ends a mutual recursion
    m = re.search(r'^mutual\n(.*?def packed_elem_op.*?)(/-- Type[^\n]*\ndef packed_horiz.*?)^end\n', open(d + '/InsnSimd.lean').read(), re.S | re.M)
    head, *arms = re.split(r'\n(?=  \| \.)', m[1])
    six = [a for a in arms if re.match(r'  \| \.PB_(Add|Sub|SatAddS|SatSubS|FAdd|FSub) ', a)]
    copy = '\n'.join([head.replace('packed_elem_op', 'packed_horiz_op'), *six, '  | _ => throw Sail.Error.Exit\n\n'])
    edit(d + '/InsnSimd.lean', m[0], copy + m[2].replace('packed_elem_op', 'packed_horiz_op') + '\n' + m[1] + '\n')
    # 8. jrcxz: the width is read before it is used in a type
    sub(d + '/InsnDispatch.lean', r'let (count_reg ←) do (.*?)\(← \((get_address_size \w+)\)\)', r'let asz ← \3\n' + 50 * ' ' + r'let \1 \2asz')
    # 9. the handlers in step elaborate as blocks
    t = open(d + '/FetchExecute.lean').read(); step = t[t.index('def step'):]
    edit(d + '/FetchExecute.lean', step, step.replace('(fun the_exception => \n', '(fun the_exception => do\n').replace('sailTryCatch ((do', 'sailTryCatchE ((do'))


{'lean-sail': lean_sail, 'arm-lean': arm_lean, 'x86-sail': x86_sail, 'x86-lean': x86_lean}[sys.argv[1]](*sys.argv[2:])
