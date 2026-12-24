'use strict'
const fs=require('node:fs')
const path=require('node:path')
const {createHash}=require('node:crypto')
const assert=require('node:assert/strict')
const {verify}=require('./independent.cjs')

const manifest=[
  ['atlas','twelve.json',
   '0a24ab473a7d0ac6aa78d21a5f1f2072230cce0e80fcbf2e1dfdaa3375e290df'],
  ['verdict','all-directions/verdict.json',
   'b60db69630a4aa1232c6c2a75e675f45819d5b906b291e00b9b728b1b5496964'],
  ['finite','all-directions/finite.json',
   'de7187e7cdf1e6b3ca89ae501824e64893b1cf6451a598dffde2270af276b421'],
  ['six','mixed/witnesses.json',
   'bc73a017bc84385190c4a82ecdef21f7ab35ded79d1fd6cdc73860a02b6b4036'],
  ['eighteen','stride18/rows.json',
   '5458c3633c2f694a4ff066180d240ef0d215b92ff5e5f2a6674c5eb7469a55e3']
]
function load(live=false) {
  const files={}
  for (const [key,file,digest] of manifest) {
    const buf=fs.readFileSync(path.join(__dirname,path.basename(file)))
    assert.equal(createHash('sha256').update(buf).digest('hex'),digest,file)
    if (live) {
      assert.ok(buf.equals(fs.readFileSync(path.join(__dirname,'..',file))),file)
      if (key==='atlas'||key==='verdict'||key==='finite')
        assert.ok(buf.equals(fs.readFileSync(path.join(__dirname,'../audit-directions',file))),file)
    }
    files[key]=JSON.parse(buf)
  }
  return files
}
if (require.main===module) {
  assert.ok(process.argv.length===2 || (process.argv.length===3 && process.argv[2]==='--live'))
  console.log(JSON.stringify(verify(load(process.argv[2]==='--live')),null,2))
}
module.exports={load}
